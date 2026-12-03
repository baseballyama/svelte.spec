<svelte:options customElement={{ tag: 'ce-x-ex-003', shadow: { mode: 'closed' }, props: { p: {} }, extend: (C) => class extends C { x = 1; attachShadow(init) { this.sawField = this.x; this.attachCalls = (this.attachCalls ?? 0) + 1; this.attachMode = init.mode; return super.attachShadow(init); } } }} />

<script>
	let { p } = $props();
	let i;
	export function text() {
		return i.textContent;
	}
</script>

<i bind:this={i}>{p}</i>
