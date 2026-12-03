<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<pre>x</pre>
<pre onclick={f}>x</pre>
<pre onmousedown={f} onkeydown={f}>x</pre>
<pre tabindex="0">x</pre>
<pre tabindex="-1" onclick={f}>x</pre>
<pre tabindex>x</pre>
<pre aria-checked="true">x</pre>
<pre aria-label="l" aria-sort="none">x</pre>
<pre role="presentation" onclick={f}>x</pre>
<pre role="button" onclick={f}>x</pre>
<pre role="listbox">x</pre>
<pre role="gridcell">x</pre>
<pre autofocus>x</pre>
<pre scope="col">x</pre>
<pre accesskey="k">x</pre>
<pre alt="a" title="t">x</pre>
<pre href="/">x</pre>
<pre {...x}>x</pre>
