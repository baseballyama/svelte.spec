<p>p</p>

<style>
	:root.dark:has(p) { --a: yes; }
	.dark:root:has(p) { --b: yes; }
	:root[data-q]:has(p) { --c: yes; }
	:root.dark { --d: yes; }
</style>
