<svelte:options customRenderer="./renderer.js" />
<script>let { n = 1 } = $props();</script>

  <t>a {n}  b</t>
  static   text  {n}
<t>  {n}  </t>{n}<t>
	<u> x </u>
</t>

