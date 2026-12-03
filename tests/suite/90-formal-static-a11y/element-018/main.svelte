<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<details>x</details>
<details onclick={f}>x</details>
<details onmousedown={f} onkeydown={f}>x</details>
<details tabindex="0">x</details>
<details tabindex="-1" onclick={f}>x</details>
<details tabindex>x</details>
<details aria-checked="true">x</details>
<details aria-label="l" aria-sort="none">x</details>
<details role="presentation" onclick={f}>x</details>
<details role="button" onclick={f}>x</details>
<details role="listbox">x</details>
<details role="gridcell">x</details>
<details autofocus>x</details>
<details scope="col">x</details>
<details accesskey="k">x</details>
<details alt="a" title="t">x</details>
<details href="/">x</details>
<details {...x}>x</details>
