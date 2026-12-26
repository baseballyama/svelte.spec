<script>
	import { flushSync, mount } from 'svelte';
	import Component from './Component.svelte';

	/** Mounts the component, sets its variables in turn, and returns the name of the exception of each step. */
	export function attempt(steps) {
		let component;
		return [null, ...steps].map((values) => {
			try {
				if (values) component.set(values);
				else component = mount(Component, { target: document.createElement('div') });
				flushSync();
				return null;
			} catch (error) {
				return error.name;
			}
		});
	}
</script>
