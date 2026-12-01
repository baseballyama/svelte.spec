<script>import Scene from './Scene.svelte';</script>
<svelte:boundary>
	<Scene />
	{#snippet failed(error)}<p>dom caught {error.message}</p>{/snippet}
</svelte:boundary>
