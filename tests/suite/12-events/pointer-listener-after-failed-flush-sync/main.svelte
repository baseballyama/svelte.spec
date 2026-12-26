<script>
	import { flushSync } from 'svelte';
	import { on } from 'svelte/events';

	const node = document.createElement('div');
	export const get = () => node;

	export function first() {
		flushSync(() => {
			on(node, 'wheel', () => console.log('first'));
			throw new Error('expected');
		});
	}
	export function second() {
		on(node, 'wheel', () => console.log('second'));
	}
</script>
