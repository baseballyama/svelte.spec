<script>
	import { v } from './values.svelte.js';
	import Inner from './Inner.svelte';
</script>

a &lt; b{@html v.a}<i>{v.t}</i>{@html v.b}{@html v.a}<div title="&quot;<">{@html v.a}{v.t}{#if v.on}{@html v.b}<u>on</u>{:else}{@html v.a}{/if}</div><Inner />{@html v.b}
