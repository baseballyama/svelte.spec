<svelte:options runes={true} customRenderer="./a.js" />
<script>
	import One_4 from './One_4.svelte';
	import Two_4 from './Two_4.svelte';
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
	export function deep() {
		return one?.deep();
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
<p title={n}>{n}{(one ? 'y' : 'n')}{(two ? 'y' : 'n')}</p><One_4 bind:m={() => (('<' ?? '') + (n ?? '')), (v) => (n = ((v ?? '') + ('!' ?? '')))} bind:this={() => one, (v) => (one = v)} /><svelte:component this={on ? Two_4 : null} bind:m={n} bind:this={() => two, (v) => (two = v)} />
