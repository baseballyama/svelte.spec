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
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';

	/** The components, each with its thenables, the values of its variables ({ host: i } is the thenable
	 *  number i), and the steps: operations that are performed in order. */
	const PROGRAMS = [
		{
			component: C0,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":1},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["set",{"x":"x0"}],["flush"]],
				[["settle",0,"reject","e1"]],
				[["settle",1,"fulfil","v2"]],
				[["settle",1,"fulfil","v3"]],
				[["promise",2,"fulfil","done"],["tick"]],
				[["settle",1,"fulfil","v4"]],
				[["settle",0,"reject","e5"]],
				[["set",{"x":"x6"}]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["settle",1,"fulfil","v7"]]
			]
		},
		{
			component: C1,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":2},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["set",{"p":"plain"}],["flush"]],
				[["set",{"x":"x0"}]],
				[["settle",1,"reject","e1"]],
				[["promise",2,"reject","done"],["tick"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"p":{"host":1}}],["flush"]],
				[["settle",0,"reject","e3"]],
				[["settle",1,"fulfil","v4"]],
				[["settle",1,"fulfil","v5"]],
				[["settle",0,"fulfil","v6"]]
			]
		},
		{
			component: C2,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":0},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["settle",1,"reject","e0"]],
				[["set",{"x":"x1"}]],
				[["set",{"x":"x2"}],["flush"]],
				[["set",{"x":"x3"}],["flush"]],
				[["settle",0,"fulfil","v4"]],
				[["settle",0,"fulfil","v5"]],
				[["settle",1,"fulfil","v6"]],
				[["set",{"p":{"host":1}}],["tick"]],
				[["settle",0,"reject","e7"]],
				[["settle",1,"reject","e8"]]
			]
		},
		{
			component: C3,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":2},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["settle",0,"fulfil","v0"]],
				[["settle",1,"reject","e1"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"x":"x3"}],["flush"]],
				[["settle",0,"fulfil","v4"]],
				[["set",{"x":"x5"}]],
				[["promise",2,"fulfil","done"],["tick"]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["set",{"x":"x6"}]],
				[["tick"]]
			]
		},
		{
			component: C4,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":0},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["settle",1,"fulfil","v0"]],
				[["promise",2,"reject","done"],["tick"]],
				[["set",{"p":{"host":1}}],["flush"]],
				[["settle",1,"fulfil","v1"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"x":"x3"}],["flush"]],
				[["settle",1,"fulfil","v4"]],
				[["tick"]],
				[["set",{"p":{"host":0}}],["tick"]],
				[["set",{"on":true}],["flush"]]
			]
		},
		{
			component: C5,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":0},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["set",{"p":{"host":2}}],["flush"]],
				[["promise",2,"fulfil","done"],["tick"]],
				[["set",{"p":{"host":1}}],["tick"]],
				[["set",{"p":"plain"}],["tick"]],
				[["set",{"on":true}],["flush"]],
				[["set",{"p":{"host":0}}],["tick"]],
				[["set",{"on":true}],["flush"]],
				[["settle",0,"fulfil","v0"]],
				[["settle",0,"reject","e1"]],
				[["settle",0,"fulfil","v2"]]
			]
		},
		{
			component: C6,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":2},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["promise",2,"reject","done"],["tick"]],
				[["set",{"p":{"host":1}}],["flush"]],
				[["set",{"x":"x0"}],["flush"]],
				[["settle",0,"reject","e1"]],
				[["set",{"x":"x2"}]],
				[["settle",0,"fulfil","v3"]],
				[["set",{"x":"x4"}],["flush"]],
				[["set",{"x":"x5"}]],
				[["tick"]],
				[["settle",0,"fulfil","v6"]]
			]
		},
		{
			component: C7,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":1},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["settle",0,"reject","e0"]],
				[["set",{"p":"plain"}],["tick"]],
				[["set",{"x":"x1"}],["flush"]],
				[["set",{"p":{"host":1}}],["flush"]],
				[["promise",2,"reject","done"],["tick"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"p":{"host":1}}],["tick"]],
				[["set",{"on":true}],["flush"]],
				[["settle",1,"fulfil","v3"]],
				[["settle",1,"reject","e4"]]
			]
		},
		{
			component: C8,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":1},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["settle",0,"reject","e0"]],
				[["settle",1,"reject","e1"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"x":"x3"}]],
				[["settle",0,"fulfil","v4"]],
				[["settle",0,"reject","e5"]],
				[["settle",0,"reject","e6"]],
				[["settle",1,"reject","e7"]],
				[["settle",1,"fulfil","v8"]],
				[["set",{"p":{"host":1}}],["tick"]]
			]
		},
		{
			component: C9,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":1},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["set",{"x":"x0"}]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["set",{"x":"x1"}]],
				[["promise",2,"fulfil","done"],["tick"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["set",{"p":{"host":1}}],["flush"]],
				[["settle",1,"fulfil","v3"]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["settle",0,"fulfil","v4"]]
			]
		},
		{
			component: C10,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":1},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["set",{"x":"x0"}]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["set",{"p":{"host":2}}],["flush"]],
				[["promise",2,"reject","done"],["tick"]],
				[["set",{"x":"x1"}]],
				[["set",{"p":{"host":0}}],["tick"]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["set",{"p":"plain"}],["flush"]],
				[["tick"]],
				[["settle",1,"reject","e2"]]
			]
		},
		{
			component: C11,
			hosts: [{"acts":[]},{"acts":[]},"promise"],
			vars: {"p":{"host":1},"x":"x","on":true,"n":null},
			steps: [
				[],
				[["settle",1,"fulfil","v0"]],
				[["settle",1,"fulfil","v1"]],
				[["set",{"p":{"host":0}}],["flush"]],
				[["set",{"p":{"host":1}}],["tick"]],
				[["settle",1,"fulfil","v2"]],
				[["set",{"on":false}],["flush"]],
				[["set",{"x":"x3"}],["flush"]],
				[["set",{"on":true}],["flush"]],
				[["set",{"on":true}],["flush"]],
				[["promise",2,"reject","done"],["tick"]]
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
