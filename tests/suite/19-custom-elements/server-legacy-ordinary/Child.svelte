<svelte:options customElement="ce-t-server-legacy" />

<script>
	export let name = 'world';
</script>

<h1>Hello {name}!</h1>
<slot name="extra"><i>fallback</i></slot>
<slot />
