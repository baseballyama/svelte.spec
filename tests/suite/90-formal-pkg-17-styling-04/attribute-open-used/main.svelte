<details id="i">x</details>
<dialog>x</dialog>
<p>x</p>

<style>
	details[open] { color: red; }
	details#i[open] { color: red; }
	details[OPEN] { color: red; }
	details[open=""] { color: red; }
	details[open^="x" i] { color: red; }
	dialog[open] { color: red; }
	dialog[open="y" s] { color: red; }
</style>
