<svelte:options accessors />

<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Nested from './Nested.svelte';
	export let h1 = undefined;
	export const api = { hydrate, unmount, flushSync, Self };
</script>

<h1 bind:this={h1}>Hello world!</h1>
<Nested>
	<div slot="foo">
		foo override
	</div>

	default
</Nested>
