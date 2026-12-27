<svelte:options runes={true} />
<script>
	import One_3 from './One_3.svelte';
	import Two_3 from './Two_3.svelte';
	let n = $state('1');
	let on = $state('x');
	let one = $state('');
	let two = $state('');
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
<p title={n}>{n}{(one ? 'y' : 'n')}{(two ? 'y' : 'n')}</p><One_3 bind:m={n} bind:this={one} />{#if on}<Two_3 bind:m={n} bind:this={two} />{/if}
