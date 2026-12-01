<script module>
	globalThis.__scopingGlobal = 'global';
</script>

<script>
	const fromScript = __scopingGlobal;
</script>

<output>{__scopingGlobal} {fromScript} {Math.max(1, 2)} {typeof undeclaredGlobalName}</output>
