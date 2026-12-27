<svelte:options runes={false} />
<script>
	import Box_0 from './Box_0.svelte';
	import In_0 from './In_0.svelte';
	import None_0 from './None_0.svelte';
	let n = '1';
	let on = 'x';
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
<Box_0 m={n} show={on}>default <c title={n}>{n}</c><In_0 q={n} /></Box_0><None_0 m={n} />
