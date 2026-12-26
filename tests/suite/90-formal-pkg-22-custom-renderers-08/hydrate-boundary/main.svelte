<script>
	import Failed from './Failed.svelte';
	import One from './One.svelte';
	import Three from './Three.svelte';
	import { state } from './state.svelte.js';
	import { set } from './state.svelte.js';
	import { start, run } from './hydrate.js';
	export const test = (assert, flushSync, app, target, ...rest) => run(assert, flushSync, app, target, set, ...rest);
	start([{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true}]);
</script>
<p>x</p><svelte:boundary><u>{state.s}</u><One /><b></b>{#snippet failed()}failed<Failed />{/snippet}</svelte:boundary><svelte:boundary><Three />{#snippet failed()}none{/snippet}</svelte:boundary><q>{state.s}</q>
