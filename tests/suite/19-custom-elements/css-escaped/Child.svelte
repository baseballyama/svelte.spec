<svelte:options customElement="ce-t-css-escaped" />

<span class="icon"></span>

<style>
	.icon::before {
		content: "\ff";
	}
</style>
