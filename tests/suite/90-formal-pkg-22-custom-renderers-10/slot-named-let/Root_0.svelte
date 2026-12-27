<svelte:options runes={false} />
<script>
	import Box_0 from './Box_0.svelte';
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
<Box_0 m={n} show={on} let:item let:other={o}><c title={item}>{n}{item}{o}</c><s let:item slot="side">{item}{n}</s><svelte:fragment slot="frag" let:item={k}>{k}<t>{n}</t></svelte:fragment></Box_0><None_0 m={n} />
