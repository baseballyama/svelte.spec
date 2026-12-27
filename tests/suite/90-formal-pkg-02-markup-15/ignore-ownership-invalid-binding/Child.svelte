<script>
	import Next from './Next.svelte';
	let { object } = $props();
	let shown = $state([]);
	export function op(i) {
		shown[i] = true;
	}
</script>

{#if shown[0]}
	
	<div><Next bind:v={object.inner} /></div>
{/if}
{#if shown[1]}
	
	<div><!-- svelte-ignore ownership_invalid_binding--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[2]}
	
	<div><!-- svelte-ignore hydration_html_changed--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[3]}
	
	<div><!--svelte-ignore hydration_html_changed, ownership_invalid_binding prose--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[4]}
	
	<div><!-- svelte-ignore hydration_html_changed ownership_invalid_binding--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[5]}
	
	<div><!-- svelte-ignore: ownership_invalid_binding--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[6]}
	
	<div><!-- other -->
	<!-- svelte-ignore ownership_invalid_binding--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[7]}
	<!-- svelte-ignore ownership_invalid_binding-->
	<div><Next bind:v={object.inner} /></div>
{/if}
{#if shown[8]}
	<!-- svelte-ignore ownership_invalid_binding-->
	<div><!-- svelte-ignore hydration_html_changed--><Next bind:v={object.inner} /></div>
{/if}
{#if shown[9]}
	<!-- svelte-ignore hydration_html_changed-->
	<div><Next bind:v={object.inner} /></div>
{/if}
