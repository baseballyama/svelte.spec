<svelte:options runes={true} />
<script>
	import { attachment } from './record.js';
	import One_3 from './One_3.svelte';
	import Two_3 from './Two_3.svelte';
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
<One_3 m={n} {@attach attachment('first', 'fixed')} {@attach attachment('second', 'too')} />{#if on}<Two_3 m={n} />{/if}
