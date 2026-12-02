<script>let f = () => {}; let onkeyup = f;</script>
<svelte:body onclick={f} onkeydown="{f}" {onkeyup} onclickcapture={f} />
