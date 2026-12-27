<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import { attachment } from './record.js';
	import One_1 from './One_1.svelte';
	import Two_1 from './Two_1.svelte';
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
<One_1 m={n} {@attach attachment('first', 'fixed')} {@attach attachment('second', 'too')} />{#if on}<Two_1 m={n} />{/if}
