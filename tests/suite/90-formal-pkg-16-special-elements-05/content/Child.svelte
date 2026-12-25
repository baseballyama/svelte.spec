<script>
	import { host } from './host.js';

	let { s } = $props();

	const large0 = $derived(s.v0 > 500);
	const double0 = $derived(s.v0 * 2);

	const large1 = $derived(s.v1 > 500);
	const double1 = $derived(s.v1 * 2);

	const large2 = $derived(s.v2 > 500);
	const double2 = $derived(s.v2 * 2);

	const large3 = $derived(s.v3 > 500);
	const double3 = $derived(s.v3 * 2);
</script>

<svelte:window bind:outerWidth={() => s.v0, (v) => (s.v0 = v)} bind:outerHeight={() => s.v1, (v) => (s.v1 = v)} bind:devicePixelRatio={() => s.v2, (v) => (s.v2 = v)} bind:scrollY={() => s.v3, (v) => (s.v3 = v)} />

<output>{host.text(s.v0)}</output>
<p title={host.text(s.v0)}>{#if large0}<b>{double0}</b>{:else}<i>small</i>{/if}</p>
<p title={host.text(s.v1)}>{#if large1}<b>{double1}</b>{:else}<i>small</i>{/if}</p>
<p title={host.text(s.v2)}>{#if large2}<b>{double2}</b>{:else}<i>small</i>{/if}</p>
<p title={host.text(s.v3)}>{#if large3}<b>{double3}</b>{:else}<i>small</i>{/if}</p>
