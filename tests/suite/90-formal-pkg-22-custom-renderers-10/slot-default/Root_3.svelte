<svelte:options runes={false} />
<script>
	import Box_3 from './Box_3.svelte';
	import In_3 from './In_3.svelte';
	import None_3 from './None_3.svelte';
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
<Box_3 m={n} show={on}>default <c title={n}>{n}</c><In_3 q={n} /></Box_3><None_3 m={n} />
