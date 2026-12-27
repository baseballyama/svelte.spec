<svelte:options runes={false} customRenderer="./a.js" />
<script>
	import One_2 from './One_2.svelte';
	import Two_2 from './Two_2.svelte';
	let n = '1';
	let on = 'x';
	let one = '';
	let two = '';
	export function set() {
		n = ((n ?? '') + ('+' ?? ''));
	}
	export function get() {
		return n;
	}
	export function off() {
		on = '';
	}
	export function again() {
		on = 'x';
	}
	export function inner() {
		return one?.bump();
	}
	export function inner2() {
		return two?.bump();
	}
	export function read() {
		return two?.value();
	}
	export function refs() {
		return (((one ? 'y' : 'n') ?? '') + ((two ? 'y' : 'n') ?? ''));
	}
</script>
<p title={n}>{n}{(one ? 'y' : 'n')}{(two ? 'y' : 'n')}</p><One_2 bind:m={n} bind:this={one} />{#if on}<Two_2 bind:m={n} bind:this={two} />{/if}
