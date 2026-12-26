<script module lang="ts">
	import type { A } from './a.js';
	import { type B } from './b.js';
</script>

<script lang="ts">
	import { loaded } from './loaded.js';
	import type C from './c.js';
	import type * as D from './d.js';
	import { type E } from './e.js';
	import { type F, type F2 as G } from './f.js';
	import { type H, h as i } from './h.js';
	import j, { type J } from './j.js';
	import { type N, n } from './n.js';
	import './k.js';
	import {} from './l.js';
	import * as m from './m.js';
	let x: A | B | C | D.X | E | F | G | H | J | N = [i, j, m.x, n];
</script>

<p>{loaded.join(',')}</p>
