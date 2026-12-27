<script>
	import { v } from './values.svelte.js';
	import Shapes from './Shapes.svelte';
	import Option from './Option.svelte';
	import Html from './Html.svelte';
</script>

<svg>{@html v.a}<g>{@html v.a}</g>{#if v.on}{@html v.a}{:else}<path />{@html v.a}{/if}<foreignObject>{@html v.a}<p>p</p></foreignObject><foreignObject>{@html v.b}</foreignObject><a>{@html v.a}<rect /></a><Shapes /><Option /><svelte:element this={v.tag}>{@html v.a}</svelte:element></svg><Html />{@html v.b}<svelte:element this={v.tag} xmlns="http://www.w3.org/2000/svg">{@html v.a}<path /></svelte:element><svelte:element this={v.tag}>{@html v.b}</svelte:element>
