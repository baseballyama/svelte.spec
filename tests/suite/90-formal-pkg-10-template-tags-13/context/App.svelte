<script>
	import { v } from './values.svelte.js';
	import Inner from './Inner.svelte';
</script>

<table>
	<!-- c -->
	{@html v.a}
</table><table>{@html v.a}<tbody></tbody></table><table>{#if v.on}{@html v.a}{/if}</table><svelte:element this={v.tag}>{@html v.a}</svelte:element><div><Inner /></div><div>{@html v.a}</div>
