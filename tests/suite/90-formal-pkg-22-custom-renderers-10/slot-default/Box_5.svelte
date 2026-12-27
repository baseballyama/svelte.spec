<svelte:options runes={false} customRenderer="./embed.js" />
<script>
	export let m = 'd';
	export let show = 'x';
	let own = 'own';
	export function unused() {
		own = '';
	}
</script>
<box><slot item={m}>unused</slot></box>{#if show}<again><slot item={((own ?? '') + (m ?? ''))} other="lit"></slot></again>{/if}<slot name="side" item={own}>no side {own}</slot><slot name="frag" item={m}><f>no frag</f></slot>
