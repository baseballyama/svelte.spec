<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import One_2 from './One_2.svelte';
	import Two_2 from './Two_2.svelte';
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
</script>
<One_2 m={n} {@attach attachment('first', 'fixed')} {@attach attachment('second', 'too')} />{#if on}<Two_2 m={n} />{/if}
