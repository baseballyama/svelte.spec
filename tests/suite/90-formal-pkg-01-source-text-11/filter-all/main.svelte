<svelte:options accessors customElement="x-a" />

<script>
	let { a, b } = $props();
	const first = a;
	let plain = 0;
	const f = () => (plain += 1);
</script>

<img src="x" />
<div is="x"></div>
<button onclick={f}>{plain}{first}{b}</button>
<input autofocus />

<style>
	.unused {
		color: red;
	}
</style>
