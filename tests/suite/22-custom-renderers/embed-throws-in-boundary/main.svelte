<script>import Scene from './Scene.svelte';</script>
<svelte:boundary>
	<p>before</p><Scene />
	{#snippet failed(e)}<p>failed: {e.message}</p>{/snippet}
</svelte:boundary>
