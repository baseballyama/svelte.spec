<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<p class="a">{const x = 1}{x}</p>
<C y={1}>{const x = 1}{x}</C>
<ul><li>{const x = 1}{x}<li>{const x = 1}{x}</ul>
<select><option>{const x = 1}{x}</option></select>
<table><tbody><tr><td>{const x = 1}{x}</td></tr></tbody></table>
<slot>{const x = 1}{x}</slot>
<C><svelte:fragment slot="a">{const x = 1}{x}</svelte:fragment></C>
<svg><title>{const x = 1}{x}</title></svg>
<svelte:boundary>{#snippet failed()}{const x = 1}{x}{/snippet}</svelte:boundary>
