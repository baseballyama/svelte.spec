<svelte:options runes={true} />
<script>
	import One_0 from './One_0.svelte';
	import Two_0 from './Two_0.svelte';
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
<p title={n}>{n}{(one ? 'y' : 'n')}{(two ? 'y' : 'n')}</p><One_0 bind:m={n} bind:this={one} />{#if on}<Two_0 bind:m={n} bind:this={two} />{/if}
