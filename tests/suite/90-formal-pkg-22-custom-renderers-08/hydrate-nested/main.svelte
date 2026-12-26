<script>
	import One from './One.svelte';
	import { state } from './state.svelte.js';
	import { set } from './state.svelte.js';
	import { start, run } from './hydrate.js';
	export const test = (assert, flushSync, app, target, ...rest) => run(assert, flushSync, app, target, set, ...rest);
	start([{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true},{"node":["el","link"],"box":["fragment"],"old":[["text","old"]],"destroy":true}]);
</script>
<section><p>x</p><One /></section><q>{state.s}</q>
