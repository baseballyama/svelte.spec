<table>{@html '<tr><td>x</td></tr>'}</table>
<table>{@html '<tr><td>y</td></tr>'}{#if true}<tbody><tr><td>z</td></tr></tbody>{/if}</table>
<svelte:element this={'table'}>{@html '<tr><td>w</td></tr>'}</svelte:element>
