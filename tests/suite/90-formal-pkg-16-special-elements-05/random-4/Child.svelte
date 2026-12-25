<script>
	import { host } from './host.js';

	let { s } = $props();

	$effect(() => {
		if (s.v7 !== undefined) s.v4 = s.v7;
	});
</script>

<svelte:window bind:outerWidth={() => s.v0, (v) => (s.v0 = v)} bind:outerHeight={() => s.v1, (v) => (s.v1 = v)} bind:devicePixelRatio={() => s.v2, (v) => (s.v2 = v)} bind:scrollX={() => s.v3, (v) => (s.v3 = v)} bind:scrollY={() => s.v4, (v) => (s.v4 = v)} />
<svelte:document bind:activeElement={() => s.v5, (v) => (s.v5 = v)} bind:visibilityState={() => s.v6, (v) => (s.v6 = v)} />

<output>{host.text(s.v0)}</output>
<output>{host.text(s.v1)}</output>
<output>{host.text(s.v2)}</output>
<output>{host.text(s.v3)}</output>
<output>{host.text(s.v4)}</output>
<output>{host.text(s.v5)}</output>
<output>{host.text(s.v6)}</output>
