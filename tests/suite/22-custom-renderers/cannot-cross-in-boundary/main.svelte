<script>import Scene from './Scene.svelte';</script>
<svelte:boundary>
	<p>before</p><Scene />
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
