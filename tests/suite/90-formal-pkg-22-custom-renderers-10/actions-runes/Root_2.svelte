<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { onMount } from 'svelte';
	import { action, attachment, log } from './record.js';
	import Child_2 from './Child_2.svelte';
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
<p title={n} use:one={n} use:two={'fixed'} {@attach attachment('three', n)} {@attach attachment('four', 'fixed')}><b use:deep={on}>x</b></p>{#if on}<i use:five={n} {@attach attachment('six', n)}></i>{/if}<Child_2 m={n} />
