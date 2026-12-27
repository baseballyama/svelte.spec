<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	import First_1 from './First_1.svelte';
	import Second_1 from './Second_1.svelte';
	import Third_1 from './Third_1.svelte';
	log('root', '');
	let n = $state('1');
	let on = $state('x');
	$effect.pre(() => {
		const value = n;
		log('rootpre', value);
		return () => log('rootpre off', value);
	});
	$effect(() => {
		const value = n;
		log('rootfx', value);
		return () => log('rootfx off', value);
	});
	onMount(() => {
		log('root mount');
		return () => log('root unmount');
	});
	onDestroy(() => log('root gone'));
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
	export function off() {
		on = '';
	}
	export function again() {
		on = 'x';
	}
</script>
<First_1 m={n} />{#if on}<Second_1 m={n} />{/if}<Third_1 />
