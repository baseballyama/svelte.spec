<script>
	let { e = '' } = $props();
</script>

<p title="[&#10;]" data-a='[&#10;]' data-c=[&#10;] data-d="[&#10;]{e}"></p>
<p title="[&#10]" data-a='[&#10]' data-c=[&#10] data-d="[&#10]{e}"></p>
<p title="[&#010;]" data-a='[&#010;]' data-c=[&#010;] data-d="[&#010;]{e}"></p>
<p title="[&#xA;]" data-a='[&#xA;]' data-c=[&#xA;] data-d="[&#xA;]{e}"></p>
<p title="[&#xa]" data-a='[&#xa]' data-c=[&#xa] data-d="[&#xa]{e}"></p>
<p title="[&#X00A;]" data-a='[&#X00A;]' data-c=[&#X00A;] data-d="[&#X00A;]{e}"></p>
<p title="[&NewLine;]" data-a='[&NewLine;]' data-c=[&NewLine;] data-d="[&NewLine;]{e}"></p>
<p title="[a&#10;&#10;b]" data-a='[a&#10;&#10;b]' data-c=[a&#10;&#10;b] data-d="[a&#10;&#10;b]{e}"></p>
<p title="[&NewLine;1]" data-a='[&NewLine;1]' data-c=[&NewLine;1] data-d="[&NewLine;1]{e}"></p>
