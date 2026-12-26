<script>
	let n = $state('5');
	let s = $state('a');
	let u = $state(null);
	export function next() {
		n = '7';
		s = 'b c';
		u = 'true';
	}
</script>

<!-- about a11y_accesskey, a11y_positive_tabindex, a11y_no_noninteractive_tabindex -->
<p accesskey={s} tabindex={n} aria-hidden={u}>{s}<b accesskey="k" tabindex="5">{n}</b></p>
<!-- about a11y_missing_attribute -->
<img title={s} class="i {s}">
<!-- about a11y_invalid_attribute, a11y_consider_explicit_label, a11y_unknown_aria_attribute -->
<a href="#" aria-foo={u}></a>
<!-- about a11y_unknown_role -->
<i role="foo" style:width="{n}px">x</i>
<!-- about a11y_missing_content -->
<h1></h1>
