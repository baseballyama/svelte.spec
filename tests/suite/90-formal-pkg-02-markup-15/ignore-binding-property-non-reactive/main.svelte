<script>
	const plain = { text: 'a' };
	let shown = $state([]);
	export function op(i) {
		shown[i] = true;
	}
</script>

{#if shown[0]}
	
	<div><input bind:value={plain.text} /></div>
{/if}
{#if shown[1]}
	
	<div><!-- svelte-ignore binding_property_non_reactive--><input bind:value={plain.text} /></div>
{/if}
{#if shown[2]}
	
	<div><!-- svelte-ignore hydration_html_changed--><input bind:value={plain.text} /></div>
{/if}
{#if shown[3]}
	
	<div><!--svelte-ignore hydration_html_changed, binding_property_non_reactive prose--><input bind:value={plain.text} /></div>
{/if}
{#if shown[4]}
	
	<div><!-- svelte-ignore hydration_html_changed binding_property_non_reactive--><input bind:value={plain.text} /></div>
{/if}
{#if shown[5]}
	
	<div><!-- svelte-ignore: binding_property_non_reactive--><input bind:value={plain.text} /></div>
{/if}
{#if shown[6]}
	
	<div><!-- other -->
	<!-- svelte-ignore binding_property_non_reactive--><input bind:value={plain.text} /></div>
{/if}
{#if shown[7]}
	<!-- svelte-ignore binding_property_non_reactive-->
	<div><input bind:value={plain.text} /></div>
{/if}
{#if shown[8]}
	<!-- svelte-ignore binding_property_non_reactive-->
	<div><!-- svelte-ignore hydration_html_changed--><input bind:value={plain.text} /></div>
{/if}
{#if shown[9]}
	<!-- svelte-ignore hydration_html_changed-->
	<div><input bind:value={plain.text} /></div>
{/if}
