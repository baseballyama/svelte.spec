<script>
	import Inner from './Inner.svelte';
	import One from './One.svelte';
	import Two from './Two.svelte';
	import { state } from './state.svelte.js';
	import { set } from './state.svelte.js';
	import { start, run } from './hydrate.js';
	export const test = (assert, flushSync, app, target, ...rest) => run(assert, flushSync, app, target, set, ...rest);
	start([{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[],"destroy":true}]);
</script>
<p>x</p>{#if state.b}<u>{state.s}</u><One /><b></b>{:else}<Two />{/if}{#each state.l as i (i)}<i>{i}</i><Inner {i} />{/each}<q></q>
