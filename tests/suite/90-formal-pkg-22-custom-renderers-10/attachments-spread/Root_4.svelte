<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import One_4 from './One_4.svelte';
	import Two_4 from './Two_4.svelte';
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
<One_4 m={n} {@attach attachment('first', 'fixed')} {@attach attachment('second', 'too')} />{#if on}<Two_4 m={n} />{/if}
