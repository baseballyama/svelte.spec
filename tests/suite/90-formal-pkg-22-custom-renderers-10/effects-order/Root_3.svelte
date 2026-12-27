<svelte:options runes={true} />
<script>
	import { onDestroy, onMount } from 'svelte';
	import { log } from './record.js';
	import First_3 from './First_3.svelte';
	import Second_3 from './Second_3.svelte';
	import Third_3 from './Third_3.svelte';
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
<First_3 m={n} />{#if on}<Second_3 m={n} />{/if}<Third_3 />
