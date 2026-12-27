<script>
	import { v } from './values.svelte.js';
</script>

<div id="a" contenteditable="true">{@html (v.n, v.a)}</div><ul id="b">{@html v.b}</ul>
