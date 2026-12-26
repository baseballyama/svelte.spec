<script module>
	import { hydrate, unmount } from 'svelte';
	import { Run } from './rt.svelte.js';
	import Self from './main.svelte';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';

	/** The components, each with its thenables, the values of its variables ({ host: i } is the thenable
	 *  number i), and the steps: operations that are performed in order. */
	const PROGRAMS = [
		{
			component: C0,
			hosts: [{"acts":[]},{"acts":[]}],
			vars: {"p":{"host":0},"x":"x"},
			steps: [
				[],
				[["set",{"x":"y"}],["flush"]],
				[["settle",0,"fulfil","v"]],
				[["set",{"p":{"host":1}}],["flush"]],
				[["settle",0,"fulfil","old"]],
				[["settle",1,"reject","e"]]
			]
		},
		{
			component: C1,
			hosts: ["promise"],
			vars: {"p":{"host":0},"x":"x"},
			steps: [
				[],
				[["promise",0,"fulfil","v"],["tick"]]
			]
		},
		{
			component: C2,
			hosts: ["promise"],
			vars: {"p":{"host":0},"x":"x"},
			steps: [
				[],
				[["promise",0,"reject","e"],["tick"]]
			]
		},
		{
			component: C3,
			hosts: [{"acts":[]}],
			vars: {"p":{"host":0},"x":"x"},
			steps: [
				[],
				[["settle",0,"reject","e"]],
				[["settle",0,"fulfil","v"]]
			]
		},
		{
			component: C4,
			hosts: [{"acts":[]}],
			vars: {"p":{"host":0},"on":true,"x":"x"},
			steps: [
				[],
				[["set",{"on":false}],["flush"]],
				[["settle",0,"reject","e"]]
			]
		},
		{
			component: C5,
			hosts: [{"acts":[]}],
			vars: {"p":{"host":0},"x":"x"},
			steps: [
				[],
				[["settle",0,"fulfil","v"]]
			]
		},
		{
			component: C6,
			hosts: [{"acts":[]}],
			vars: {"p":{"host":0},"x":"x"},
			steps: [
				[],
				[["settle",0,"fulfil","v"]]
			]
		}
	];
	const start = () => PROGRAMS.map((program) => new Run(program));
</script>

<script>
	let { runs = start() } = $props();

	// the server output, before this instance hydrates it
	const source = typeof document === 'undefined' ? '' : (document.querySelector('main')?.innerHTML ?? '');
	export const api = { hydrate, unmount, Self, source, start };
</script>

{#each runs as run}
	{@const Component = run.program.component}
	<section><Component {...run.props} /></section>
{/each}
