<script>
	let n = 1;
	let s = 'a';
	let t = true;
	export function next() {
		n = 2;
		s = 'b';
		t = false;
	}
</script>

<!-- about a11y-accesskey a11y-positive-tabindex a11y-no-noninteractive-tabindex -->
<p accesskey={s} tabindex="5">{n}</p>
{#if t}<!-- about a11y-missing-attribute --><img title={s}>{:else}<!-- about a11y-distracting-elements --><marquee>{n}</marquee>{/if}
<!-- about a11y-unknown-role -->
<i role="foo" class={s}>{s}</i>
