<script module>
	import { render } from 'svelte/server';
	import T0 from './T0.svelte';
	import T1 from './T1.svelte';
	import T2 from './T2.svelte';

	const shown = (T) => {
		try {
			return render(T).body;
		} catch (e) {
			return `<b>${e.name}</b>`;
		}
	};
</script>

{#each [T0, T1, T2] as T}
	<li>{@html shown(T)}</li>
{/each}
