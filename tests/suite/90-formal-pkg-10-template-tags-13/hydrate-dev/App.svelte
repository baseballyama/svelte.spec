<script>
	import { v } from './values.svelte.js';
</script>

<div>{@html v.a}</div><p>{@html v.a}x{@html v.same}</p>{#if v.on}{@html v.b}{/if}{#if v.other}<i>{@html v.a}</i>{:else}<u>{@html v.a}</u>{/if}<div>{@html v.num}</div><div>{@html v.none}</div>
<!-- svelte-ignore hydration_html_changed -->
{@html v.a}
<!-- svelte-ignore hydration_html_changed -->
<section>{@html v.a}{#if v.on}<b>{@html v.b}</b>{/if}</section>
<!-- svelte-ignore hydration_html_changed -->
{#if v.on}{@html v.b}{/if}
<!-- svelte-ignore hydration_attribute_changed -->
{@html v.b}<div>{@html v.empty}</div>
