<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<body>x</body>
<body onclick={f}>x</body>
<body onmousedown={f} onkeydown={f}>x</body>
<body tabindex="0">x</body>
<body tabindex="-1" onclick={f}>x</body>
<body tabindex>x</body>
<body aria-checked="true">x</body>
<body aria-label="l" aria-sort="none">x</body>
<body role="presentation" onclick={f}>x</body>
<body role="button" onclick={f}>x</body>
<body role="listbox">x</body>
<body role="gridcell">x</body>
<body autofocus>x</body>
<body scope="col">x</body>
<body accesskey="k">x</body>
<body alt="a" title="t">x</body>
<body href="/">x</body>
<body {...x}>x</body>
