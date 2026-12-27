<svelte:options runes={true} />
<script>
	import { attachment } from './record.js';
	import One_0 from './One_0.svelte';
	import Two_0 from './Two_0.svelte';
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
<One_0 m={n} {@attach attachment('first', 'fixed')} {@attach attachment('second', 'too')} />{#if on}<Two_0 m={n} />{/if}
