<svelte:options runes={false} />
<script>
	import Box_3 from './Box_3.svelte';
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
<Box_3 m={n} show={on} let:item let:other={o}><c title={item}>{n}{item}{o}</c><s let:item slot="side">{item}{n}</s><svelte:fragment slot="frag" let:item={k}>{k}<t>{n}</t></svelte:fragment></Box_3><None_3 m={n} />
