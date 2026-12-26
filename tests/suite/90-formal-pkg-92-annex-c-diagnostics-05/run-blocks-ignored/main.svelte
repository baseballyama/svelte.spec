<script>
	let n = $state(1);
	let xs = $state([1, 2, 3]);
	let t = $state(true);
	export function next() {
		n = 2;
		xs = [3, 1];
		t = false;
	}
</script>

{#if t}
	<!-- svelte-ignore a11y_distracting_elements -->
	<marquee>{n}</marquee>
{:else}
	<!-- svelte-ignore a11y_missing_attribute -->
	<img title="t{n}">
{/if}
<!-- svelte-ignore a11y_accesskey -->
{#each xs as x (x)}<li accesskey="a">{x}</li>{:else}<b accesskey="b">none</b>{/each}
<!-- svelte-ignore a11y_figcaption_index -->
<figure>x{#key n}<b>{n}</b>{/key}<figcaption>c</figcaption>x</figure>
{#snippet r(a)}<!-- svelte-ignore a11y_label_has_associated_control --><label>{a}</label>{/snippet}
{@render r(n)}
