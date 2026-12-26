<script module>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';

	/** The components, each with the values of the server and those of the client. */
	const RUNS = [
		[C0, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}],
		[C0, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}],
		[C0, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}],
		[C0, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}],
		[C0, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}],
		[C0, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}],
		[C1, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}],
		[C1, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}],
		[C1, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}],
		[C1, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}],
		[C1, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}],
		[C1, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}],
		[C2, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}],
		[C2, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}],
		[C2, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}],
		[C2, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}],
		[C2, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}, {"xs":[{"id":"a0","n":1,"l":["a0"]}]}],
		[C2, {"xs":[{"id":"a0","n":1,"l":["a0"]},{"id":"a1","n":2,"l":["a0","a1"]},{"id":"a2","n":3,"l":[]},{"id":"a3","n":4,"l":["a0"]}]}, {"xs":[{"id":"bb0","n":2,"l":["bb0","bb1"]},{"id":"bb1","n":3,"l":[]}]}],
		[C3, {"xs":[1,2,3]}, {"xs":[3]}],
		[C3, {"xs":[1,2,3]}, {"xs":[4,5,1,2]}],
		[C3, {"xs":[3]}, {"xs":[1,2,3]}],
		[C3, {"xs":[3]}, {"xs":[4,5,1,2]}],
		[C3, {"xs":[4,5,1,2]}, {"xs":[1,2,3]}],
		[C3, {"xs":[4,5,1,2]}, {"xs":[3]}]
	];
</script>

<script>
	let { side = 1 } = $props();

	// the server output, before this instance hydrates it
	const source = typeof document === 'undefined' ? '' : (document.querySelector('main')?.innerHTML ?? '');
	export const api = { hydrate, unmount, Self, source };
</script>

{#each RUNS as run}
	{@const Component = run[0]}
	<section><Component {...run[side]} /></section>
{/each}
