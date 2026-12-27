<script module>
	import { render } from 'svelte/server';
	import T0 from './T0.svelte';
	import T1 from './T1.svelte';
	import T2 from './T2.svelte';
	import T3 from './T3.svelte';
	import T4 from './T4.svelte';
	import T5 from './T5.svelte';
	import T6 from './T6.svelte';
	import T7 from './T7.svelte';
	import T8 from './T8.svelte';
	import T9 from './T9.svelte';
	import T10 from './T10.svelte';

	const shown = (T) => {
		try {
			return render(T).body;
		} catch (e) {
			return `<b>${e.name}</b>`;
		}
	};
</script>

{#each [T0, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10] as T}
	<li>{@html shown(T)}</li>
{/each}
