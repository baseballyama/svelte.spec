<svelte:options runes={true} customRenderer="./host.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	import Child_6 from './Child_6.svelte';
	const deep = action('deep');
	const five = action('five');
	const one = action('one');
	const two = action('two');
	let n = $state('1');
	let on = $state('x');
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
	export function off() {
		on = '';
	}
	export function again() {
		on = 'x';
	}
	onMount(() => {
		log('root mount');
		return () => log('root unmount');
	});
</script>
<p title={n} use:one={n} use:two={'fixed'} {@attach attachment('three', n)} {@attach attachment('four', 'fixed')}><b use:deep={on}>x</b></p>{#if on}<i use:five={n} {@attach attachment('six', n)}></i>{/if}<Child_6 m={n} />
