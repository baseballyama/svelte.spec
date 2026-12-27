<svelte:options runes={true} />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	import First_0 from './First_0.svelte';
	import Second_0 from './Second_0.svelte';
	import Third_0 from './Third_0.svelte';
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
<First_0 m={n} />{#if on}<Second_0 m={n} />{/if}<Third_0 />
