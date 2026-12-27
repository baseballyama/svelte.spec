<script>
	let { a, n } = $props();
	let s = $state('<i>&amp;</i>');
</script>

<p>a &lt; b &amp; c {a}{n}{null}{undefined}{false}{0}{[1, null, 2]}</p><div>{@html s}-{@html n}</div><pre> a
{'\n x'}</pre><br /><div><style>p > a { color: red }</style></div><svg><circle r={n + 1}></circle><text>{s}</text></svg>{s}
