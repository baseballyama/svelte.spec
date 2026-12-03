<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<header>x</header>
<header onclick={f}>x</header>
<header onmousedown={f} onkeydown={f}>x</header>
<header tabindex="0">x</header>
<header tabindex="-1" onclick={f}>x</header>
<header tabindex>x</header>
<header aria-checked="true">x</header>
<header aria-label="l" aria-sort="none">x</header>
<header role="presentation" onclick={f}>x</header>
<header role="button" onclick={f}>x</header>
<header role="listbox">x</header>
<header role="gridcell">x</header>
<header autofocus>x</header>
<header scope="col">x</header>
<header accesskey="k">x</header>
<header alt="a" title="t">x</header>
<header href="/">x</header>
<header {...x}>x</header>
